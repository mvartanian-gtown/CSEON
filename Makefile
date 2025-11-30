# CSEON Makefile
# Templated from https://github.com/fboulnois/modern-makefile/blob/master/Makefile

# program name and source directories
BIN_NAME := cseon2
SRC_DIRS :=


# general program flags
#MY_CFLAGS =  -D_GLIBCXX_ASSERTIONS -O3 -pthread -fmax-errors=9 -IxxHash -I. -L. -maes -march=native
MY_CFLAGS =   -U_FORTIFY_SOURCE -D_FORTIFY_SOURCE=3 -D_GLIBCXX_ASSERTIONS -O3 -pthread -fmax-errors=9 -IxxHash -I. -L. -maes -march=skylake-avx512 -fstrict-flex-arrays=3 -fstack-clash-protection -fstack-protector-strong  -Wtrampolines -Wbidi-chars=any -fcf-protection=full -fno-delete-null-pointer-checks -fno-strict-overflow -fno-strict-aliasing -ftrivial-auto-var-init=zero  -fwrapv -fwrapv-pointer -ftrapv  -Wuninitialized -Wanalyzer-use-of-uninitialized-value -fhardened -Whardened -fexceptions 
#MY_CFLAGS =  -D_GLIBCXX_ASSERTIONS -g -pthread -fmax-errors=9 -IxxHash -I. -L. -maes -march=skylake-avx512
MY_LIBS   = -lm -lzstd
WARNINGS  = -pedantic -Wall -Wextra -Walloc-zero -Wcast-qual -Wdouble-promotion -Wduplicated-branches -Wduplicated-cond -Wfloat-equal -Wformat=2 -Wformat-signedness -Wlogical-op -Wshadow -Wswitch-enum -Wunused-macros -Wwrite-strings -Werror=format-security
LDFLAGS= -Wl,-O1 -Wl,--sort-common -Wl,--as-needed -Wl,-z,relro -Wl,-z,now -Wl,-z,pack-relative-relocs -Wl,-z,noexecstack


# language specific options
CFLAGS    = -std=c23
CXXFLAGS  = -std=c++23

# compiler defaults
CC  = gcc
CXX = g++

### Advanced: You should generally not need to modify anything below this line
###============================================================================

## If no source dirs are specified use files in current working directory
##-----------------------------------------------------------------------------
ifeq ($(SRC_DIRS),)
	SRC_DIRS := .
endif

## Check if the software being built is a shared library
##-----------------------------------------------------------------------------
BIN_SHARED := $(filter -shared,$(MY_CFLAGS))

## If no program name is specified use current directory name or a.out
##-----------------------------------------------------------------------------
EMPTY :=
SPACE := $(EMPTY) $(EMPTY)
ifeq ($(BIN_NAME),)
	BIN_NAME := $(lastword $(subst /,$(SPACE),$(subst $(SPACE),_,$(CURDIR))))
	ifneq ($(BIN_SHARED),)
		BIN_NAME := $(addsuffix .so,$(addprefix lib,$(BIN_NAME)))
	endif
endif
ifeq ($(BIN_NAME),)
	BIN_NAME := a.out
endif

## Find source files in specified directories and name objects and dependencies
##-----------------------------------------------------------------------------
SRC_FILES := cseon2.cpp
#SRC_EXTS  := .c .C .cc .cp .cpp .CPP .cxx .c++
#SRC_FILES := $(foreach dir,$(SRC_DIRS),$(wildcard $(addprefix $(dir)/*,$(SRC_EXTS))))
SRC_CXX   := $(filter-out %.c,$(SRC_FILES))
OBJECTS   := $(addsuffix .o,$(basename $(SRC_FILES)))
DEPENDS   := $(OBJECTS:.o=.d)

## Compiler and linker related actions
##-----------------------------------------------------------------------------
CMP_C := $(CC) $(MY_CFLAGS) $(CFLAGS) $(CPPFLAGS) $(WARNINGS) -MD
LNK_C := $(CC) $(MY_CFLAGS) $(CFLAGS) $(CPPFLAGS) $(LDFLAGS)

CMP_CXX := $(CXX) $(MY_CFLAGS) $(CXXFLAGS) $(CPPFLAGS) $(WARNINGS) -MD
LNK_CXX := $(CXX) $(MY_CFLAGS) $(CXXFLAGS) $(CPPFLAGS) $(LDFLAGS)

## Clear built-in .SUFFIXES and set .PHONY targets
##-----------------------------------------------------------------------------
.SUFFIXES:

.PHONY: all clean objects

## Debug values of makefile variables, to check use 'make print-VARNAME'
##-----------------------------------------------------------------------------
print-%: ; @echo $*=$($*)

## Build everything
##-----------------------------------------------------------------------------
all: $(BIN_NAME)

## Clean up build
##-----------------------------------------------------------------------------
clean:
	$(RM) $(DEPENDS) $(OBJECTS) $(BIN_NAME) $(BIN_NAME).exe

## Build object files
##-----------------------------------------------------------------------------
objects: $(OBJECTS)

%.o: %.c
	$(CMP_C) -c $< -o $@

%.o: %.C
	$(CMP_CXX) -c $< -o $@

%.o: %.cc
	$(CMP_CXX) -c $< -o $@

%.o: %.cp
	$(CMP_CXX) -c $< -o $@

%.o: %.cpp
	$(CMP_CXX) -c $< -o $@

%.o: %.CPP
	$(CMP_CXX) -c $< -o $@

%.o: %.cxx
	$(CMP_CXX) -c $< -o $@

%.o: %.c++
	$(CMP_CXX) -c $< -o $@

## Build dependencies
##-----------------------------------------------------------------------------
-include $(DEPENDS)

## Build executable
##-----------------------------------------------------------------------------
$(BIN_NAME): $(OBJECTS)
ifeq ($(SRC_CXX),)
	$(LNK_C) $(OBJECTS) $(MY_LIBS) -o $@
else
	$(LNK_CXX) $(OBJECTS) $(MY_LIBS) -o $@
endif
ifeq ($(BIN_SHARED),)
	@echo To execute program, type ./$@
else
	@echo To link shared library, use $@
endif

